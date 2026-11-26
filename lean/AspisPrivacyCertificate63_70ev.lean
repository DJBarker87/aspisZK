import AspisPrivacyCertificate63_70eu

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- All byte kinds of the original literal transcript, including starts and advances. -/
def TranscriptKind70 : Kind35 → Prop
  | .semEmpty | .semRoot | .sem14 | .semRound | .semClaims | .semEndpoint
  | .open27 | .open28 | .open29 | .open30 | .open31 | .open32 | .finalAbsorb
  | .semanticStart | .openingStart | .squeeze | .advance => True
  | _ => False

/-- An original whole-domain transcript-state answer; all attachments are local. -/
structure TranscriptPoint70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) where
  address : Bytes
  kind : Kind35
  kind_added : TranscriptKind70 kind
  shape_added : Shape35 s.publicInput.pubBytes.length kind address
  domain_added : address ∈ domain

def transcriptPointAddress70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : TranscriptPoint70 H s store domain) : Bytes := p.address

theorem transcript_kind_ne70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : TranscriptPoint70 H s store domain) (kind : Kind35)
    (kind_added : ¬ TranscriptKind70 kind) : kind ≠ p.kind := by
  intro equal_added
  exact kind_added (equal_added.symm ▸ p.kind_added)

/-- Source safety separates a transcript answer from all other byte kinds. -/
theorem transcript_other_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (b : Bytes) (domain_added : b ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind ≠ p.kind)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind b) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ sourceHash35 s store cut u sigma b := by
  intro equal_added
  have addresses_added := source_injective35 s store cut u sigma guard_added safe_added domain_added
    p.domain_added equal_added.symm
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ shape_added
    p.shape_added kind_added addresses_added

#print axioms transcript_kind_ne70
#print axioms transcript_other_answer_ne70
end PTOP.AspisPrivacyCertificate62
