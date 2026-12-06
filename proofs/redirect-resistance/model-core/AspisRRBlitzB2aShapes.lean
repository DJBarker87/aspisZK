import AspisRRBlitzB2aCounter
import AspisRR97ParserAudit
import AspisRR220Bytes

/-! Initial-frame separation for a provider's statement-indexed byte grammar.
This grammar says nothing about acceptance, collisions, or oracle execution. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

def TranscriptFrame (x : AspisRR.Public) (q : Bytes) : Prop :=
  (∃ root, q = AspisRR.Fixed.semanticStartAddress x root) ∨
  (∃ s row payload, q = RawTranscriptFrameBytes.absorb s row payload) ∨
  (∃ s, q = AspisRR.Fixed.challengeInput s) ∨
  (∃ s, q = AspisRR.Fixed.advanceInput s) ∨
  (∃ s, q = RawTranscriptFrameBytes.reseed x.tag s)

theorem start_domain (x : AspisRR.Public) (root : State) :
    (AspisRR.Fixed.semanticStartAddress x root).take 42 = RawTranscriptFrameBytes.semanticDomain := by
  have hlen : RawTranscriptFrameBytes.semanticDomain.length = 42 := rfl
  simp only [AspisRR.Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit, List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem start_ne_absorb (x : AspisRR.Public) (root s : State) (row : Nat) (payload : Bytes) :
    AspisRR.Fixed.semanticStartAddress x root ≠ RawTranscriptFrameBytes.absorb s row payload := by
  intro eq
  apply AspisRR.Round97.absorb_not_initial s row payload
  rw [← eq]
  exact start_domain x root

theorem start_ne_advance (x : AspisRR.Public) (root s : State) :
    AspisRR.Fixed.semanticStartAddress x root ≠ AspisRR.Fixed.advanceInput s := by
  intro eq
  have lower := AspisRR.Round220.start_length x root
  rw [eq] at lower
  simp only [AspisRR.Fixed.advanceInput, List.length_append, bytes_length, List.length_singleton] at lower
  omega

theorem start_ne_reseed (x : AspisRR.Public) (root s : State) (tag : AspisV8R19.DuplexFrames.Byte) :
    AspisRR.Fixed.semanticStartAddress x root ≠ RawTranscriptFrameBytes.reseed tag s := by
  intro eq
  have lower := AspisRR.Round220.start_length x root
  have dom : RawTranscriptFrameBytes.openingDomain.length = 29 := rfl
  rw [eq] at lower
  simp only [RawTranscriptFrameBytes.reseed, List.length_append, bytes_length, List.length_singleton, dom] at lower
  omega

/-- If a delivered provider point has this grammar for its own statement, a
new statement's initial frame cannot contact it. No domain-prefix event is
needed for the initial-versus-absorb case: byte 32 already separates them. -/
theorem initial_contact_binds (x y : AspisRR.Public) (root : State)
    (frame : TranscriptFrame y (AspisRR.Fixed.semanticStartAddress x root)) :
    x.pubBytes = y.pubBytes := by
  rcases frame with ⟨r, e⟩ | ⟨s, row, payload, e⟩ | ⟨s, e⟩ | ⟨s, e⟩ | ⟨s, e⟩
  · exact AspisRR.Round77.start_public x y root r e
  · exact (start_ne_absorb x root s row payload e).elim
  · exact (AspisRR.Round76.start_ne_challenge x root s e).elim
  · exact (start_ne_advance x root s e).elim
  · exact (start_ne_reseed x root s y.tag e).elim

theorem initial_not_foreign_frame (x y : AspisRR.Public) (root : State)
    (different : x.pubBytes ≠ y.pubBytes) :
    ¬ TranscriptFrame y (AspisRR.Fixed.semanticStartAddress x root) :=
  fun frame => different (initial_contact_binds x y root frame)

/-- The zero-budget counterexample also uses an explicit transcript grammar,
not an arbitrary predicate classifying every possible address as transcript. -/
theorem statementBoundChain_grammar_counterexample (D : LiteralByteProtocol.Decoder)
    (iv : State) (x y : AspisRR.Public) (different : x.pubBytes ≠ y.pubBytes) :
    ¬ AspisRR.RealReuseKS.StatementBoundChain D (fun q => ∃ z, TranscriptFrame z q) iv 0 := by
  apply statementBoundChain_zero_counterexample D _ iv x y different
  refine ⟨x, Or.inr (Or.inr (Or.inl ⟨SelectedTranscriptParams.params.iv, ?_⟩))⟩
  unfold ivSqueeze
  rw [FS2.Duplex.squeezeA, FS2.Duplex.Addr.toBytes_ofBytes]
  rfl

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.start_domain
#check AspisRR.BlitzB2a.start_ne_absorb
#check AspisRR.BlitzB2a.start_ne_advance
#check AspisRR.BlitzB2a.start_ne_reseed
#check AspisRR.BlitzB2a.initial_contact_binds
#check AspisRR.BlitzB2a.initial_not_foreign_frame
#check AspisRR.BlitzB2a.statementBoundChain_grammar_counterexample
#print axioms AspisRR.BlitzB2a.start_domain
#print axioms AspisRR.BlitzB2a.start_ne_absorb
#print axioms AspisRR.BlitzB2a.start_ne_advance
#print axioms AspisRR.BlitzB2a.start_ne_reseed
#print axioms AspisRR.BlitzB2a.initial_contact_binds
#print axioms AspisRR.BlitzB2a.initial_not_foreign_frame
#print axioms AspisRR.BlitzB2a.statementBoundChain_grammar_counterexample
