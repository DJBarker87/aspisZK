import AspisPinnedInput
import AspisR33Protocol
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisR1

/-- The actual R33 transcript on the fixed proof supplier; no assigned
challenge vector or alternate transcript is introduced. -/
abbrev pinnedTranscript (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (n : Nat) :=
  AspisR33.transcriptR33 (AspisR33.protocolR33 D E) pinnedInput.stored H
    pinnedInput.statement pinnedInput.proof n
end AspisRefine.Pinned
