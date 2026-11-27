import R1SemanticPublicCodecComplete

/-! A model-domain obstruction to identifying PIN2's binding-suffixed public
bytes with the existing strict semantic-public wire encoder. No model edits. -/
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisR1

/-- The strict model parser rejects every public payload longer than 1455.
No byte computation or concrete table evaluation is used. -/
theorem public_oversized_rejected (bytes : List SemanticPublicWire.Byte)
    (hl : 1455 < bytes.length) : SemanticPublicWire.parsePublic bytes = none := by
  cases h : SemanticPublicWire.parsePublic bytes with
  | none => rfl
  | some pub =>
    have hb := SemanticPublicCodecComplete.parsed_length_bound bytes pub h
    omega

/-- Even a model-encoded wire, with otherwise arbitrary contents, is rejected
when followed by PIN2's minimum binding suffix (pool32 + deployment32 + tag1).
This includes canonical wires; no weakened parser is substituted. -/
theorem public_binding_suffix_rejected (wire : SemanticPublicWire.Wire)
    (suffix : List SemanticPublicWire.Byte) (hs : 65 ≤ suffix.length) :
    SemanticPublicWire.parsePublic (SemanticPublicWire.encode wire ++ suffix) = none := by
  apply public_oversized_rejected
  rw [List.length_append, SemanticPublicWireRoundTrip.encode_length]
  cases wire <;> dsimp only [] <;> omega

/-- On the model's own canonical domain, adding the minimum PIN2 suffix
changes success to rejection. This is a satisfiable canonical domain by
SemanticPublicWireSurjective.exists_wire, not an assumed parsing equality. -/
theorem canonical_public_binding_mismatch (wire : SemanticPublicWire.Wire)
    (hc : PublicOptionShape.canonical (SemanticPublicWire.toPublic wire))
    (suffix : List SemanticPublicWire.Byte) (hs : 65 ≤ suffix.length) :
    SemanticPublicWire.parsePublic (SemanticPublicWire.encode wire) =
        some (SemanticPublicWire.toPublic wire) ∧
      SemanticPublicWire.parsePublic (SemanticPublicWire.encode wire ++ suffix) = none := by
  exact ⟨SemanticPublicWireRoundTrip.parsePublic_encode wire hc,
    public_binding_suffix_rejected wire suffix hs⟩

/-- Explicit satisfiability check on the model's canonical transfer domain.
Zero arrays stay as constant functions; no codec bytes are evaluated. -/
theorem public_binding_mismatch_satisfiable :
    ∃ wire : SemanticPublicWire.Wire,
      PublicOptionShape.canonical (SemanticPublicWire.toPublic wire) ∧
      SemanticPublicWire.parsePublic (SemanticPublicWire.encode wire) =
        some (SemanticPublicWire.toPublic wire) ∧
      SemanticPublicWire.parsePublic
        (SemanticPublicWire.encode wire ++ List.replicate 65 0) = none := by
  let wire : SemanticPublicWire.Wire := .transfer ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 0
  have hc : PublicOptionShape.canonical (SemanticPublicWire.toPublic wire) := by
    simp [wire, SemanticPublicWire.toPublic, PublicOptionShape.canonical]
  exact ⟨wire, hc, canonical_public_binding_mismatch wire hc _ (by simp)⟩

#print axioms public_binding_mismatch_satisfiable

#print axioms public_oversized_rejected
#print axioms public_binding_suffix_rejected
#print axioms canonical_public_binding_mismatch
end AspisRefine.Semantic
