import AspisR33FinalShape
import AspisRec40FinalLiteral

/-! R33 phase 2c literal certificate shape. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. The effective row 33 is unconditionally a payload. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalLiteral
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

def LateLiteral (pf : LiteralProtocol.Proof) : Prop :=
  ∀ i, 34 ≤ i → i < 40 → ∃ b, pf i = .payload b

theorem lateLiteral_of_canon (pf : LiteralProtocol.Proof)
    (h : FinalShape.LatePayload (R16CanonReduction.proof pf)) :
    LateLiteral (R16CanonReduction.proof pf) := by
  intro i hlo hhi
  obtain ⟨b, hb⟩ := h i hlo hhi
  rw [R16CanonReduction.erase_proof] at hb
  exact ⟨b, AspisRec40.FinalLiteral.canon_message_payload i (by omega) (by omega) (pf i) b hb⟩

theorem lateLiteral_enrich (w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof)
    (h : LateLiteral pf) : LateLiteral (RawCutTranscriptRun.proof w pf) := by
  intro i hlo hhi
  obtain ⟨b, hb⟩ := h i hlo hhi
  exact ⟨b, by change CanonicalCutEnrichedTranscript.enrichMessage w (pf i) = _; rw [hb]; rfl⟩

theorem effective_lateLiteral (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (hlate : LateLiteral pf) :
    AspisRec40.FinalLiteral.LateLiteral (effectiveProof D stored H pub pf) := by
  intro i hlo hhi
  by_cases he : i = 33
  · subst i
    simpa only [effectiveProof, if_true] using
      FinalShape.derived_payload stored (transcriptR33 (pr D) stored H pub pf 33)
  · rw [effectiveProof_off33 D stored H pub pf i he]
    exact hlate i (by omega) hhi

#print axioms lateLiteral_of_canon
#print axioms lateLiteral_enrich
#print axioms effective_lateLiteral
end AspisR33.FinalLiteral
end
