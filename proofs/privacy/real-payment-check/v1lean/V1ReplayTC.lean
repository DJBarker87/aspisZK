import V1UniformCoordinates
import ComposeReplayXc

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open AspisV8R19.SourceDuplexStep
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Challenge decoder plus every transcript answer retained by the observation.
This is protocol-only, including absorb/advance answers, not just squeezes. -/
def replayTCReads : Finset (Block33 × Nat) :=
  reads40.toFinset ∪ (Finset.range 115).image transcriptCoordinateX

def replayTCPositions : Finset (Block33 × Nat) := replayTCReads.filter tcIndex33
abbrev ReplayTC := ↥replayTCPositions

def publicTCReader (t : ReplayTC → State) : Reader40 := fun b i =>
  if h : (b,i) ∈ replayTCPositions then t ⟨(b,i),h⟩ else 0

/-- Explicit coverage obligation, not an accepted new headline premise. -/
def CoversReplayTC {O : Type} (p : Code33 O) : Prop :=
  ∀ q ∈ replayTCPositions, q ∈ indexCover33 p

def replayTCIn {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (q : ReplayTC) : TCIndex33 p :=
  ⟨⟨q.val,hc q.val q.property⟩,(Finset.mem_filter.mp q.property).2⟩

theorem replayTCIn_injective {O : Type} (p : Code33 O) (hc : CoversReplayTC p) :
    Function.Injective (replayTCIn p hc) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun r : TCIndex33 p => r.val.val) h

theorem tcReader_nonTC {O : Type} (p : Code33 O) (t : TCIndex33 p → State)
    (q : Block33 × Nat) (hq : ¬tcIndex33 q) : tcReader40 p t q.1 q.2 = 0 := by
  have hn : ¬∃ r : TCIndex33 p, r.val.val = q := by
    rintro ⟨r,hr⟩
    exact hq (hr ▸ r.property)
  simp only [tcReader40, dif_neg hn]
  rfl

theorem replayTC_reader_agrees {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (t : TCIndex33 p → State) (q : Block33 × Nat) (hq : q ∈ replayTCReads) :
    tcReader40 p t q.1 q.2 = publicTCReader (t ∘ replayTCIn p hc) q.1 q.2 := by
  by_cases ht : tcIndex33 q
  · have hm : q ∈ replayTCPositions := Finset.mem_filter.mpr ⟨hq,ht⟩
    rw [tcReader40_eq p t q.1 q.2 (hc q hm) ht]
    simp only [publicTCReader, dif_pos hm, Function.comp_apply, replayTCIn]
  · have hm : q ∉ replayTCPositions := fun h => ht (Finset.mem_filter.mp h).2
    rw [tcReader_nonTC p t q ht]
    simp only [publicTCReader, dif_neg hm]

theorem decode_replayTC {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (t : TCIndex33 p → State) :
    decodeTC40 p t = decodeControl40 (publicTCReader (t ∘ replayTCIn p hc)) := by
  apply decode_reads40
  intro q hq
  exact replayTC_reader_agrees p hc t q
    (Finset.mem_union_left _ (List.mem_toFinset.mpr hq))

theorem transcript_replayTC {O : Type} (p : Code33 O) (hc : CoversReplayTC p)
    (t : TCIndex33 p → State) :
    transcriptAnswersX (tcReader40 p t) =
      transcriptAnswersX (publicTCReader (t ∘ replayTCIn p hc)) := by
  unfold transcriptAnswersX
  apply List.map_congr_left
  intro i hi
  exact replayTC_reader_agrees p hc t (transcriptCoordinateX i)
    (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (List.mem_range.mp hi),rfl⟩))

/-- Decoder and full retained transcript have ONE joint law, not merely
separate marginal laws. TR and field-output dependence are still separate. -/
def publicTCVisible (t : ReplayTC → State) :=
  (decodeControl40 (publicTCReader t),transcriptAnswersX (publicTCReader t))

attribute [local irreducible] replayTCReads replayTCPositions publicTCReader replayTCIn
  decodeControl40 transcriptAnswersX Finset.univ
attribute [-instance] Subtype.instDecidableEq

theorem replayTC_joint_law {O : Type} (p : Code33 O) (hc : CoversReplayTC p) :
    push uniform (fun t : TCIndex33 p → State =>
      (decodeTC40 p t,transcriptAnswersX (tcReader40 p t))) =
    push uniform publicTCVisible := by
  have hf : (fun t : TCIndex33 p → State =>
      (decodeTC40 p t,transcriptAnswersX (tcReader40 p t))) =
      (fun t => publicTCVisible (t ∘ replayTCIn p hc)) := by
    funext t
    unfold publicTCVisible
    rw [decode_replayTC p hc t, transcript_replayTC p hc t]
  rw [hf]
  exact push_uniform_coordinates (replayTCIn p hc) (replayTCIn_injective p hc) publicTCVisible

#print axioms replayTCIn_injective
#print axioms tcReader_nonTC
#print axioms replayTC_reader_agrees
#print axioms decode_replayTC
#print axioms transcript_replayTC
#print axioms replayTC_joint_law
end V1Close
