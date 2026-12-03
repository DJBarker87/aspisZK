import RplPremB2aPredicates

/-! ParserByBytes is about the statement parser, not the leaf encodings or
the serializer. Both directions below expose that independent interface. -/
noncomputable section
open Classical
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames
open ManySpend.RplPrem.Alignment
variable {Statement Nullifier : Type}

/-- Every byte-based statement decoder supplies the exact requested codec. -/
def byteParser (decode : Bytes → Option Statement) (nulls : Statement → List Nullifier) :
    PublicParser Pub Statement Nullifier := ⟨fun x => decode x.pubBytes,nulls⟩

theorem codec_byBytes (decode : Bytes → Option Statement) (nulls : Statement → List Nullifier) :
    ParserByBytes (byteParser decode nulls) := by
  intro x y h
  exact congrArg decode h

/-- Explicit retained condition for a pre-existing parser. -/
theorem codec_of_refinement (V : PublicParser Pub Statement Nullifier)
    (decode : Bytes → Option Statement) (h : ∀ x, V.parse x = decode x.pubBytes) :
    ParserByBytes V := by
  intro x y hxy
  rw [h x,h y,hxy]

/-- Counterexample to claiming the codec for an arbitrary PublicParser.
Public.tag is not a function of Public.pubBytes in its declared type. -/
def tagParser : PublicParser Pub (Fin 256) Unit := ⟨fun x => some x.tag,fun _ => []⟩

theorem tagParser_not_byBytes (x : Pub) : ¬ ParserByBytes tagParser := by
  intro h
  have he := h {x with tag := 0} {x with tag := 1} rfl
  have bad : (0 : Fin 256) = 1 := Option.some.inj he
  exact (by decide : (0 : Fin 256) ≠ 1) bad
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.codec_byBytes
#print axioms ManySpend.RplPrem.B2a.codec_of_refinement
#print axioms ManySpend.RplPrem.B2a.tagParser_not_byBytes
