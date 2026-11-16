import AspisDigFrames
import AspisDigLengthDomain

/-! Length arithmetic for the emitted transcript request constructors.
These local source-helper results do not reify verify_hooked control flow. -/
set_option autoImplicit false
namespace AspisRefine.RequestLengths
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

theorem arrayBytes_length (state : DigestBytes) : (Transcript.arrayBytes state).length = 32 := by
  simpa [Transcript.arrayBytes] using state.property

theorem tagged_length (state : DigestBytes) (tag : U8) :
    (flatten (Transcript.taggedParts state tag)).length = 33 := by
  rw [Transcript.tagged_frame]
  simp [arrayBytes_length]

theorem start_length (state : DigestBytes) (variant : Transcript.Variant) :
    (flatten (Transcript.newParts state variant)).length = 62 := by
  rw [Transcript.start_frame]
  simp [RawTranscriptFrameBytes.openingDomain, arrayBytes_length]

theorem absorb_length (s : State) (row : U8) (payload : Slice U8) :
    (flatten (Transcript.absorbParts ⟨bytesOf s, ()⟩ row payload)).length =
      38 + payload.val.length := by
  rw [Transcript.absorb_frame]
  simp [RawTranscriptFrameBytes.absorb, RawTranscriptFrameBytes.lengthBytes, bytes]
  omega

/-- Covers a slice of the bounded packed proof, as well as the shorter expanded
semantic and opening suppliers. The caller must establish this slice bound. -/
theorem absorb_bounded (s : State) (row : U8) (payload : Slice U8)
    (h : payload.val.length ≤ 55815) :
    (flatten (Transcript.absorbParts ⟨bytesOf s, ()⟩ row payload)).length ≤
      LengthDomain.verifierLength := by
  rw [absorb_length]
  dsimp [LengthDomain.verifierLength]
  omega

/-- Both R-BIND public sizes fit; root is always the 32-byte State. -/
theorem public_length (pub : Bytes) (root : State) :
    (RawTranscriptFrameBytes.publicInit pub root).length = 75 + pub.length := by
  simp [RawTranscriptFrameBytes.publicInit, RawTranscriptFrameBytes.semanticDomain,
    RawTranscriptFrameBytes.lengthBytes, bytes]
  omega

theorem public_bounded (pub : Bytes) (root : State) (h : pub.length ≤ 1524) :
    (RawTranscriptFrameBytes.publicInit pub root).length ≤ LengthDomain.verifierLength := by
  rw [public_length]
  dsimp [LengthDomain.verifierLength]
  omega

/-- The selected model message carrier gives a tighter absorb bound of 3751,
independently of row, prefix, oracle, and supplied message contents. -/
theorem model_absorb_bounded (s : State) (row : Nat) (m : SelectedTranscriptParams.Message) :
    (RawTranscriptFrameBytes.absorb s row m.val).length ≤ 3751 := by
  have hm := m.property
  simp only [RawTranscriptFrameBytes.absorb, List.length_append, bytes,
    List.length_ofFn, List.length_cons, List.length_nil]
  dsimp [SelectedTranscriptParams.D] at hm
  omega

#print axioms arrayBytes_length
#print axioms tagged_length
#print axioms start_length
#print axioms absorb_length
#print axioms absorb_bounded
#print axioms public_length
#print axioms public_bounded
#print axioms model_absorb_bounded
end AspisRefine.RequestLengths
