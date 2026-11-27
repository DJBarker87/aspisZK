import AspisPrivacyCertificate63_68q
import AspisPrivacyCertificate63_68r

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The binding address expression has no occurrence-specific operands. -/
def canonicalBindingFrame68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) : ExtraFrame :=
  .attemptBinding (H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
    (H s.publicInput.pubBytes) (s.data k).coins.1).address)
    (H s.publicInput.pubBytes) (s.data k).coins.1

theorem entry_canonical_binding68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (e : SourceEntry36s H s store) :
    bindingFrame (entryContext35 H (sourceEntryData36s H s store e) s.publicInput e.entry) =
      canonicalBindingFrame68 H s e.attempt := by
  have nonce_added : e.entry.sec.nonce = (s.data e.attempt).coins.1 :=
    get_secrets_nonce36s _ _ _ e.entry.secrets
  simp only [bindingFrame,entryContext35,sourceEntryData36s,attemptData7,backbone21,
    ComposeObligations26P.preludeContext26,canonicalBindingFrame68,nonce_added,answer]
  rfl

/-- A fixed attempt's binding rereads are one and the same frame TERM for
EVERY oracle/input point, not just an accidental address alias on Good. -/
theorem canonical_binding_structural68 {Z C D : Type} (H : Z → Hash)
    (s : Z → CallInputs21 C D) (i j : Nat) (attempt_equal_added : i = j) :
    ∀ z, canonicalBindingFrame68 (H z) (s z) i = canonicalBindingFrame68 (H z) (s z) j := by
  intro z
  rw [attempt_equal_added]

#print axioms entry_canonical_binding68
#print axioms canonical_binding_structural68
end PTOP.AspisPrivacyCertificate62
