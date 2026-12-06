import RplPremB2aPredicates

/-! Counterexample before provider-conformance claims: an arbitrary exposed
parameter can list a classified transcript absorb outside the forty-row bound.
This is a configuration counterexample, not a reachable payment assertion. -/
noncomputable section
open Classical
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

def outside40 : Bytes := RawTranscriptFrameBytes.absorb (fun _ => 0) 40 []

theorem outside40_classified : TranscriptShape outside40 := Or.inl ⟨_,40,[],rfl⟩

theorem outside40_not_frame (x : AspisRR.Public) : ¬ TranscriptFrame40 x outside40 := by
  intro h
  have hlen : outside40.length = 34 := by simp [outside40,RawTranscriptFrameBytes.absorb,bytes_length]
  rcases h with ⟨root,he⟩ | ⟨s,row,pay,hr,he⟩ | ⟨s,he⟩ | ⟨s,he⟩ | ⟨s,he⟩
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp only [AspisRR.Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      List.length_append,bytes_length,List.length_singleton] at hh
    have hd : RawTranscriptFrameBytes.semanticDomain.length = 42 := rfl
    have hb : (RawTranscriptFrameBytes.lengthBytes x.pubBytes.length).length = 4 := by
      simp [RawTranscriptFrameBytes.lengthBytes]
    rw [hd,hb] at hh
    omega
  · have hh := congrArg (fun q : Bytes => q[33]?) he
    have hl (t : State) (r : Nat) (p : Bytes) :
        (RawTranscriptFrameBytes.absorb t r p)[33]? = some (RawTranscriptFrameBytes.label r) := by
      simp [RawTranscriptFrameBytes.absorb,List.getElem?_append_right,bytes_length]
    rw [outside40,hl,hl] at hh
    have hv := congrArg Fin.val (Option.some.inj hh)
    simp only [RawTranscriptFrameBytes.label,Fin.val_mk] at hv
    have hm : (160+row)%256 = 160+row := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hv
    norm_num at hv
    omega
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp [AspisRR.Fixed.challengeInput,bytes_length] at hh
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp [AspisRR.Fixed.advanceInput,bytes_length] at hh
  · have hh := congrArg List.length he
    rw [hlen] at hh
    simp [RawTranscriptFrameBytes.reseed,RawTranscriptFrameBytes.openingDomain,bytes_length] at hh

theorem arbitrary_exposure_fails (wire : ManySpend2.AspisPublication.Publication) :
    ¬ (∀ pub : ManySpend2.AspisPublication.Publication, ∀ q,
      q ∈ ([outside40] : List Bytes) → TranscriptShape q → TranscriptFrame40 pub.statement q) := by
  intro h
  exact outside40_not_frame wire.statement (h wire outside40 (by simp) outside40_classified)
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.outside40_classified
#print axioms ManySpend.RplPrem.B2a.outside40_not_frame
#print axioms ManySpend.RplPrem.B2a.arbitrary_exposure_fails
