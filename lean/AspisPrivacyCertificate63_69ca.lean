import AspisPrivacyCertificate63_69bz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Static kind separation for an actual public precommit. ADDED facts are
public validity and a literal different-kind shape certificate. -/
theorem precommit_ne_shape69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (kind : Kind35) (a : Bytes)
    (shape_added : Shape35 x.pubBytes.length kind a) (different_added : kind ≠ .precommit) :
    (ExtraFrame.precommit x.pubBytes variant digest nonce).address ≠ a := by
  exact different_kinds35 _ (public_guard35 x guard_added).1 .precommit kind _ _
    (extra_shape35 x guard_added (.precommit x.pubBytes variant digest nonce) rfl) shape_added
    (Ne.symm different_added)

/-- Raw semantic rows with four-byte-aligned payloads exclude every public
precommit, without any answer comparison. The payload fact is ADDED local. -/
theorem precommit_ne_semantic_reads69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce : State) (z : Row4)
    (payload_added : z.payload.length % 4 = 0) :
    ∀ e ∈ z.reads x, e.1 ≠ (ExtraFrame.precommit x.pubBytes variant digest nonce).address := by
  intro e member_added
  simp only [Row4.reads,List.mem_cons,List.not_mem_nil,or_false] at member_added
  rcases member_added with rfl | rfl | rfl
  · exact Ne.symm (precommit_absorb_separation35 x guard_added variant digest nonce _ _ _ _ payload_added).1
  · exact Ne.symm (precommit_ne_shape69 x guard_added variant digest nonce .squeeze _ (squeeze_shape35 _ _) (by decide))
  · exact Ne.symm (precommit_ne_shape69 x guard_added variant digest nonce .advance _ (advance_shape35 _ _) (by decide))

/-- Opening absorb lengths supply separation directly in their own grammar.
The sole ADDED local fact is payload alignment. -/
theorem precommit_ne_opening_absorb69 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (variant : Fin 256) (digest nonce before : State) (row : Nat) (payload : Bytes)
    (payload_added : payload.length % 4 = 0) :
    (ExtraFrame.precommit x.pubBytes variant digest nonce).address ≠
      (OpeningFrame5.absorb before row payload).address := by
  intro equal_added
  have length_added := congrArg List.length equal_added
  rw [(extra_lengths35 x.pubBytes variant variant digest digest nonce digest digest digest row).2.1,
    source_opening_length35] at length_added
  have public_added := (public_guard35 x guard_added).1
  omega

#print axioms precommit_ne_shape69
#print axioms precommit_ne_semantic_reads69
#print axioms precommit_ne_opening_absorb69
end PTOP.AspisPrivacyCertificate62
